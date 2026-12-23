// C++26 P2900R14 contracts + bounded array & loop verification (both PROVED and REFUTED cases)
int bounded_sum_ok(int n)
    pre(n >= 0 && n <= 8)
    post(r: r >= 0 && r <= 28)
{
    int arr[8] = { 0, 1, 2, 3, 4, 5, 6, 7 };
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += arr[i];
    }
    return sum;
}

int bounded_sum_bad_post(int n)
    pre(n >= 0 && n <= 8)
    post(r: r <= 20)
{
    int arr[8] = { 0, 1, 2, 3, 4, 5, 6, 7 };
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += arr[i];
    }
    return sum;
}
